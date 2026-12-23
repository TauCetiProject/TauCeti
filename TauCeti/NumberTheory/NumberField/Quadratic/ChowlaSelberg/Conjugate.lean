/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Quadratic.ChowlaSelberg
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Lattice
public import TauCeti.NumberTheory.ComplexMultiplication.LatticeClass.Maximal
import TauCeti.Algebra.Algebra.Operations
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Conjugate.Section
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Isogeny.Integrality
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.WeierstrassModel
import TauCeti.NumberTheory.Multiquadratic.Quadratic.SquareIdealRepresentative
import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal
import TauCeti.NumberTheory.NumberField.Quadratic.IdealLattice.PeriodBasis

/-!
# One scale for the conjugates of a CM lattice

For a CM lattice `(L, t, a₁)` over `K = ℚ(√-d)`, `d ≡ 7 (mod 8)` prime, there is one `u ∈ ℂ` with
`area(ℂ / Λ_{L'}) · |σ u|² = π · exp(γ - Re (L'/L)(1, χ_K)) · 2π / √d` for every automorphism `σ`
of `ℂ` over `K` and every CM lattice `(L', t', σ a₁)`, and `‖ι' u‖ = 1` for every ring homomorphism
`ι'` from `ℂ` into an ultrametric normed field, such as `ℂ_[p]`: `u` is a unit at every prime.

With ideals `𝔠_𝒞`, one in each class, of product `(1)` and CM lattices `Λ_{D_𝒞} = μ_𝒞 𝔠_𝒞 Λ_L`, `u`
is a `12 h`-th root of `∏ μ_𝒞¹² Δ(D_𝒞)`. Transporting isogenies both ways gives
`Λ_{D_𝒞^σ} = σ(μ_𝒞) 𝔠_𝒞 Λ_{L'}`; then apply `TauCeti.NumberField.chowlaSelberg_classMean_covolume`.
Multiplication by `μ_𝒞 c`, `c ∈ 𝔠_𝒞`, maps `Λ_L` into `Λ_{D_𝒞}`, and by `μ_𝒞⁻¹ c'`,
`c' ∈ 𝔠_𝒞⁻¹`, maps `Λ_{D_𝒞}` into `Λ_L`, so these numbers are integral at every prime
(`PeriodPair.IsCMLattice.norm_map_le_one_of_smul_le`). As `∏ 𝔠_𝒞 = (1)`, `∏ μ_𝒞` and its inverse
are integral, and the discriminants are units
(`PeriodPair.IsCMLattice.norm_map_weierstrassCurve_Δ_eq_one`).

## Main results

* `TauCeti.NumberField.exists_covolume_mul_norm_sq_eq`: one scale `u`, a unit at every prime, with
  `area(Λ_{L'}) |σ u|² = π exp(γ - Re (L'/L)(1, χ)) 2π/√d` for all conjugate CM lattices.
* `TauCeti.NumberField.norm_map_prod_div_eq_one`: if `Λ_L = x ι(A)` and `Λ_{M i} = y i ι(𝔠 i A)`
  for CM lattices with `∏ 𝔠 i = 1`, then `∏ y i / x` is a unit at every prime.

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/CM/ChowlaSelberg.lean`, declarations
`New.CMLattice.scaledIdeal_map_mul_galConjugate_le`,
`New.CMLattice.latticeModule_galConjugate_eq_mul`,
`New.CMLattice.prod_area_mul_norm_disc_galConjugate` and `New.CMLattice.chowla_selberg` (its area
clause). The unit clause of `New.CMLattice.chowla_selberg` and `New.CMLattice.norm_prod_le_one`,
`New.QuadField.scaledIdeal_inv_mul_le_iff` and `New.CMLattice.prod_norm_eq_one`, in
`src/Lib/CM/ChowlaSelberg.lean` of leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`,
the same source, Apache 2.0, Copyright 2026 Anthropic, PBC), are adapted in
`TauCeti.NumberField.norm_map_prod_div_eq_one` and the unit clause of
`TauCeti.NumberField.exists_covolume_mul_norm_sq_eq`; there they are stated at the places
`ℂ → ℂ_[p]`, here at every ring homomorphism from `ℂ` into an ultrametric normed field.
-/

public section

noncomputable section

open Complex Module NumberField PeriodPair TauCeti.GlobalNumberFields FractionalIdeal
open scoped nonZeroDivisors Pointwise Real

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : K →+* ℂ} {d : ℕ}

/-- `c ι(J)` is the lattice of a CM lattice, for some `c`. -/
private theorem exists_isCMLattice_isIdealLattice (hK : finrank ℚ K = 2)
    (hι : ¬ ComplexEmbedding.IsReal ι) {y₀ : 𝓞 K} (hy₀ : ι y₀ = cmOmega d)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (M : PeriodPair) (r b₁ : ℂ) (c : ℂˣ), M.IsCMLattice d r b₁ ∧ IsIdealLattice ι M J c := by
  obtain ⟨P, hP⟩ := NumberFieldOrder.exists_periodPair_lattice_eq (O := maximalNumberFieldOrder K)
    hK hι (I := (maximalOrderFractionalIdealEquiv K).symm J) (by simp)
  have hPmem : ∀ z, z ∈ P.lattice ↔ ∃ y ∈ (J : FractionalIdeal (𝓞 K)⁰ K), ι y = z := fun z ↦ by
    rw [← SetLike.mem_coe, hP]
    simp [← mem_maximalOrderFractionalIdealEquiv (K := K)]
  obtain ⟨c, r, b₁, h⟩ := P.exists_isCMLattice_smul (d := d) fun l hl ↦ by
    obtain ⟨y, hy, rfl⟩ := (hPmem l).1 hl
    refine (hPmem _).2 ⟨y₀ * y, ?_, by rw [map_mul, hy₀]⟩
    simpa [Algebra.smul_def] using (J : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule.smul_mem y₀ hy
  exact ⟨c • P, r, b₁, c, h, isIdealLattice_iff.mpr fun z ↦ by
    simp [lattice_smul, hPmem]⟩

/-- If multiplying by `s ι(z)`, `z ∈ 𝔟`, maps `x ι(A)` into `y ι(B)`, then `s x = y ι(ξ)` with
`ξ 𝔟 A ≤ B`. -/
private theorem exists_le_of_mul_mem {L M : PeriodPair} {A B 𝔟 : FractionalIdeal (𝓞 K)⁰ K}
    {x y s : ℂ} (h𝔟 : 𝔟 ≠ 0) (hy : y ≠ 0) (hL : IsIdealLattice ι L A x)
    (hM : IsIdealLattice ι M B y) (h : ∀ z ∈ 𝔟, ∀ l ∈ L.lattice, s * ι z * l ∈ M.lattice) :
    ∃ ξ : K, y * ι ξ = s * x ∧ spanSingleton (𝓞 K)⁰ ξ * 𝔟 * A ≤ B := by
  obtain ⟨z₀, hz₀, hz₀𝔟⟩ := exists_ne_zero_mem_isInteger h𝔟
  rw [isIdealLattice_iff] at hL hM
  obtain ⟨α₀, -, e₀⟩ := (hL _).1 L.ω₁_mem_lattice
  obtain ⟨β₀, -, e⟩ := (hM _).1 (h _ hz₀𝔟 _ L.ω₁_mem_lattice)
  have hz : ι (algebraMap (𝓞 K) K z₀) ≠ 0 := by simpa using hz₀
  have hα : ι α₀ ≠ 0 := right_ne_zero_of_mul (e₀ ▸ L.ω₁_ne_zero)
  have hξ : y * ι (β₀ / (z₀ * α₀)) = s * x := by
    rw [map_div₀, map_mul, mul_div_assoc', e, ← e₀]
    field_simp
  refine ⟨_, hξ, mul_le.2 fun w hw α hα ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := mem_singleton_mul.1 hw
  obtain ⟨β, hβ, e'⟩ := (hM _).1 (h z hz _ ((hL _).2 ⟨α, hα, rfl⟩))
  convert hβ using 1
  refine ι.injective (mul_left_cancel₀ hy ?_)
  rw [e', map_mul, map_mul, ← mul_assoc, ← mul_assoc, hξ]
  ring

/-- Two opposite inclusions `ξ 𝔟 A ≤ B` and `ξ⁻¹ 𝔟⁻¹ B ≤ A` give `B = ξ 𝔟 A`. -/
private theorem eq_of_le_of_le {A B 𝔟 : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {ξ : K} (hξ : ξ ≠ 0)
    (h₁ : spanSingleton (𝓞 K)⁰ ξ * 𝔟 * A ≤ B)
    (h₂ : spanSingleton (𝓞 K)⁰ ξ⁻¹ * ↑𝔟⁻¹ * B ≤ A) :
    (B : FractionalIdeal (𝓞 K)⁰ K) = spanSingleton (𝓞 K)⁰ ξ * 𝔟 * A := by
  refine le_antisymm (le_of_eq_of_le ?_ (mul_le_mul_right h₂ _)) h₁
  rw [← mul_assoc, mul_mul_mul_comm (spanSingleton (𝓞 K)⁰ ξ), ← map_mul, mul_inv_cancel₀ hξ,
    map_one, one_mul, Units.mul_inv, one_mul]

omit [NumberField K] in
/-- Transport of isogenies between ideal lattices: if `𝔟 A ≤ B`, `Λ_L = x ι(A)`, `Λ_M = y ι(B)`
for CM lattices `L`, `M`, then `σ(y / x) ι(z)`, `z ∈ 𝔟`, maps `Λ_{L'}` into `Λ_{M'}`. -/
private theorem conj_mul_mem (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ) (hσ : ∀ x, σ (ι x) = ι x)
    {L M L' M' : PeriodPair} {t a₁ r b₁ t' r' : ℂ} (hC : L.IsCMLattice d t a₁)
    (hD : M.IsCMLattice d r b₁) (hC' : L'.IsNormalizedPointed t' (σ a₁))
    (hD' : M'.IsNormalizedPointed r' (σ b₁)) {A B 𝔟 : FractionalIdeal (𝓞 K)⁰ K} {x y : ℂˣ}
    (hL : IsIdealLattice ι L A x) (hM : IsIdealLattice ι M B y) (h : 𝔟 * A ≤ B) {z : K}
    (hz : z ∈ 𝔟) {l : ℂ} (hl : l ∈ L'.lattice) : σ ((y : ℂ) / x) * ι z * l ∈ M'.lattice := by
  obtain ⟨N, hN⟩ := ZLattice.exists_isIsogeny L.lattice (hL.smul_le hM h hz)
  simpa [map_mul, hσ] using hC.conjugate_mul_mem hD hd hN σ hC' hD' hl

/-- **Conjugation transports the lattice equation.** If `Λ_M = (y / x) ι(𝔠) Λ_L` for CM lattices
`L = x ι(A)` and `M = y ι(𝔠 A)`, and `L'`, `M'` are conjugate under an automorphism `σ` of `ℂ` over
`ι(K)` with `Λ_{L'} = x' ι(A')`, then `Λ_{M'} = σ(y / x) x' ι(𝔠 A')`. -/
private theorem isIdealLattice_conj (hd : d % 8 = 7) (σ : ℂ ≃+* ℂ) (hσ : ∀ x, σ (ι x) = ι x)
    {L M L' M' : PeriodPair} {t a₁ r b₁ t' r' : ℂ} (hC : L.IsCMLattice d t a₁)
    (hD : M.IsCMLattice d r b₁) (hC' : L'.IsNormalizedPointed t' (σ a₁))
    (hD' : M'.IsNormalizedPointed r' (σ b₁)) {A A' B' 𝔠 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {x y x' y' : ℂˣ} (hL : IsIdealLattice ι L A x) (hM : IsIdealLattice ι M (𝔠 * A) y)
    (hL' : IsIdealLattice ι L' A' x') (hM' : IsIdealLattice ι M' B' y') :
    IsIdealLattice ι M' (𝔠 * A') (σ ((y : ℂ) / x) * x') := by
  obtain ⟨ξ, hξ, h₁⟩ := exists_le_of_mul_mem 𝔠.ne_zero y'.ne_zero hL' hM' fun z hz l hl ↦
    conj_mul_mem hd σ hσ hC hD hC' hD' hL hM le_rfl hz hl
  obtain ⟨η, hη, h₂⟩ := exists_le_of_mul_mem (𝔠⁻¹).ne_zero x'.ne_zero hM' hL' fun z hz l hl ↦
    conj_mul_mem hd σ hσ hD hC hD' hC' hM hL
      (le_of_eq (by rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel_left])) hz hl
  have hy : σ ((y : ℂ) / x) * σ ((x : ℂ) / y) = 1 := by
    rw [← map_mul, show (y : ℂ) / x * (x / y) = 1 by field_simp, map_one]
  have hξη : ξ * η = 1 := ι.injective (mul_left_cancel₀ (mul_ne_zero y'.ne_zero x'.ne_zero) (by
    rw [map_mul, map_one, mul_one]
    linear_combination (↑x' * ι η) * hξ + σ ((y : ℂ) / x) * ↑x' * hη + ↑x' * ↑y' * hy))
  have hξ0 : ξ ≠ 0 := left_ne_zero_of_mul_eq_one hξη
  rw [eq_inv_of_mul_eq_one_right hξη] at h₂
  rw [← hξ]
  rw [eq_of_le_of_le hξ0 h₁ h₂, mul_assoc] at hM'
  refine isIdealLattice_iff.mpr fun z ↦ ?_
  simp [isIdealLattice_iff.mp hM' z, mem_singleton_mul, mul_assoc]

/-- The area of `c ι(I)` is `|c|² N(I) √|d_K| / 2`. -/
private theorem IsIdealLattice.covolume_eq (hK : finrank ℚ K = 2)
    (hι : ¬ ComplexEmbedding.IsReal ι) {L : PeriodPair}
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {c : ℂ} (hc : c ≠ 0) (h : IsIdealLattice ι L I c) :
    ZLattice.covolume L.lattice =
      ‖c‖ ^ 2 * (absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * √|(discr K : ℝ)| / 2 := by
  have hL : L.lattice = c • ((I : Submodule (𝓞 K) K).restrictScalars ℤ).map
      ι.toAddMonoidHom.toIntLinearMap := by
    ext z
    simp [isIdealLattice_iff.mp h z, Submodule.mem_smul_pointwise_iff_exists]
  have : IsTotallyComplex K := .of_finrank_le_two_of_not_isReal hK.le hι
  rw [← Units.val_mk0 hc, ← mixedEmbedding.covolume_smul_map_fractionalIdeal hK ι I,
    Units.val_mk0, ← hL]

/-- The real identity behind the area clause: if `A_i = m_i² N_i A` with `∏ N_i = 1`,
`v^(12 n) = ∏ m_i¹² δ_i` and the mean of `log (A_i / π) + log δ_i / 6` is `g + log c - r`, then
`A v² = π exp(g - r) c`. -/
private theorem mul_sq_eq_of_mean {T : Type*} [Fintype T] [Nonempty T] {A v c g r : ℝ}
    (hA : 0 < A) (hv : 0 ≤ v) (hc : 0 < c) {m N δ : T → ℝ} (hm' : ∀ i, m i ≠ 0)
    (hN' : ∀ i, N i ≠ 0) (hδ' : ∀ i, δ i ≠ 0) (hNp : ∏ i, N i = 1)
    (hvp : v ^ (12 * Fintype.card T) = ∏ i, m i ^ 12 * δ i)
    (hS : (∑ i, (Real.log (m i ^ 2 * N i * A / π) + Real.log (δ i) / 6)) / Fintype.card T =
      g + Real.log c - r) :
    A * v ^ 2 = π * Real.exp (g - r) * c := by
  have hT : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hv0 : v ≠ 0 := by
    rintro rfl
    refine (Finset.prod_ne_zero_iff (s := Finset.univ)).2
      (fun i _ ↦ mul_ne_zero (pow_ne_zero 12 (hm' i)) (hδ' i)) ?_
    rw [← hvp, zero_pow (Nat.mul_ne_zero (by norm_num) Fintype.card_ne_zero)]
  have h1 := congrArg Real.log hvp
  have h2 := congrArg Real.log hNp
  rw [Real.log_pow, Real.log_prod fun i _ ↦ mul_ne_zero (pow_ne_zero _ (hm' i)) (hδ' i)] at h1
  rw [Real.log_prod fun i _ ↦ hN' i, Real.log_one] at h2
  rw [div_eq_iff hT] at hS
  have hlog : Real.log (A * v ^ 2 / π) = g - r + Real.log c := by
    refine mul_left_cancel₀ hT ?_
    simp only [Real.log_mul, Real.log_div, Real.log_pow, hm', hN', hδ', hA.ne', hv0,
      Real.pi_ne_zero, ne_eq, not_false_eq_true, pow_ne_zero, mul_ne_zero_iff, and_self,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 hS ⊢
    push_cast at h1 hS ⊢
    linear_combination hS + h1 / 6 - h2
  calc A * v ^ 2 = π * Real.exp (Real.log (A * v ^ 2 / π)) := by
        rw [Real.exp_log (by have := hv.lt_of_ne' hv0; positivity)]
        field_simp
    _ = _ := by rw [hlog, Real.exp_add, Real.exp_log hc, mul_assoc]

omit [NumberField K] in
/-- If `ι(𝓞 K) = ℤ + ℤ ω`, `d` prime: `ι` not real, `ω ∈ ι(𝓞 K)`, CM lattices `𝓞 K`-stable. -/
private theorem not_isReal_and_mul_mem (hp : d.Prime)
    (hι : ∀ z : ℂ, (∃ y : 𝓞 K, ι y = z) ↔ ∃ m n : ℤ, z = m + n * cmOmega d) :
    ¬ ComplexEmbedding.IsReal ι ∧ (∃ y₀ : 𝓞 K, ι y₀ = cmOmega d) ∧ ∀ {M : PeriodPair} {r b₁ : ℂ},
      M.IsCMLattice d r b₁ → ∀ (y : 𝓞 K) (l : ℂ), l ∈ M.lattice → ι y * l ∈ M.lattice := by
  obtain ⟨y₀, hy₀⟩ := (hι (cmOmega d)).2 ⟨0, 1, by simp⟩
  refine ⟨fun h ↦ ?_, ⟨y₀, hy₀⟩, fun hM y l hl ↦ ?_⟩
  · have h' := congr($(ComplexEmbedding.isReal_iff.mp h) (y₀ : K))
    rw [ComplexEmbedding.conjugate_coe_eq, hy₀, conj_eq_iff_im] at h'
    simp [cmOmega_def, hp.ne_zero] at h'
  · obtain ⟨m, n, e⟩ := (hι _).1 ⟨y, rfl⟩
    simpa [e, add_mul, mul_assoc] using
      add_mem (zsmul_mem hl m) (zsmul_mem (hM.isCMPoint.cmOmega_mul_mem hl) n)

/-- Apply the class mean to a family of scaled ideal lattices indexed by a translate
of the ideal classes. The norm product fixes the scale of the base lattice. -/
private theorem covolume_mul_norm_sq_of_idealLattices [NeZero d]
    (hD : discr K = -(d : ℤ)) (χ : DirichletCharacter ℂ d)
    (hχ : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s)
    (hK : finrank ℚ K = 2) (hιr : ¬ ComplexEmbedding.IsReal ι)
    {𝔠 : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (h_class : ∀ C, ClassGroup.mk K (𝔠 C) = C) (h_prod : ∏ C, 𝔠 C = 1)
    {L' : PeriodPair} {A' : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {x' : ℂˣ}
    (hL' : IsIdealLattice ι L' A' x') {M' : ClassGroup (𝓞 K) → PeriodPair}
    {m : ClassGroup (𝓞 K) → ℂ} (hs : ∀ C, m C ≠ 0)
    (hM'I : ∀ C, IsIdealLattice ι (M' C) ↑(𝔠 C * A') (m C * x')) {v : ℂ}
    (hvp : ‖v‖ ^ (12 * Fintype.card (ClassGroup (𝓞 K))) =
      ∏ C, ‖m C‖ ^ 12 * ‖(M' C).weierstrassCurve.Δ‖) :
    ZLattice.covolume L'.lattice * ‖v‖ ^ 2 = π * Real.exp (Real.eulerMascheroniConstant -
      (deriv χ.LFunction 1 / χ.LFunction 1).re) * (2 * π / √d) := by
  have hcov (𝒞 : ClassGroup (𝓞 K)) : ZLattice.covolume (M' 𝒞).lattice =
      ‖m 𝒞‖ ^ 2 * (absNorm (𝔠 𝒞 : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        ZLattice.covolume L'.lattice := by
    rw [(hM'I 𝒞).covolume_eq hK hιr (mul_ne_zero (hs 𝒞) x'.ne_zero),
      hL'.covolume_eq hK hιr x'.ne_zero, Units.val_mul, map_mul, norm_mul]
    push_cast
    ring
  set e := Equiv.mulRight (ClassGroup.mk K A')⁻¹
  have hre := congrArg Complex.re (chowlaSelberg_classMean_covolume ι d hD χ hχ (fun 𝒞 ↦ M' (e 𝒞))
    fun 𝒞 ↦ have hc := mul_ne_zero (hs (e 𝒞)) x'.ne_zero
      ⟨𝔠 (e 𝒞) * A', by simp [e, h_class], _, inv_ne_zero hc, by
        ext; simp only [Set.mem_image, SetLike.mem_coe, isIdealLattice_iff.mp (hM'I (e 𝒞)) _,
          exists_exists_and_eq_and, inv_mul_cancel_left₀ hc]⟩)
  rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, Fintype.sum_equiv e _
    (fun 𝒞 ↦ Real.log (ZLattice.covolume (M' 𝒞).lattice MeasureTheory.volume / π) +
      Real.log ‖(M' 𝒞).weierstrassCurve.Δ‖ / 6) fun _ ↦ rfl] at hre
  simp only [hcov] at hre
  exact mul_sq_eq_of_mean (ZLattice.covolume_pos _ _) (norm_nonneg _)
    (div_pos (by positivity) (Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos d)))
    (fun 𝒞 ↦ norm_ne_zero_iff.2 (hs 𝒞)) (fun 𝒞 ↦ by simp)
    (fun 𝒞 ↦ norm_ne_zero_iff.2 (M' 𝒞).weierstrassCurve_Δ_ne_zero)
    (by simp [← Rat.cast_prod, ← map_prod, ← Units.coe_prod, h_prod]) hvp hre

omit [NumberField K] in
/-- **The scales of a family of ideal multiples of a CM lattice multiply to a unit.** Let
`d ≡ 7 (mod 8)` be squarefree, `(L, t, a₁)` and `(M i, r i, b i)` CM lattices with `Λ_L = x ι(A)`
and `Λ_{M i} = y i ι(𝔠 i A)`, where `∏ i, 𝔠 i = 1`. Then `‖ι' (∏ i, y i / x)‖ = 1` for every ring
homomorphism `ι'` from `ℂ` into an ultrametric normed field. -/
theorem norm_map_prod_div_eq_one {F : Type*} [NormedField F] [IsUltrametricDist F]
    (hd : d % 8 = 7) (hsq : Squarefree d) {T : Type*} [Fintype T] {L : PeriodPair}
    {t a₁ : ℂ} (hC : L.IsCMLattice d t a₁) {M : T → PeriodPair} {r b : T → ℂ}
    (hM : ∀ i, (M i).IsCMLattice d (r i) (b i)) {A : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {𝔠 : T → (FractionalIdeal (𝓞 K)⁰ K)ˣ} {x : ℂˣ} {y : T → ℂˣ} (hL : IsIdealLattice ι L A x)
    (hMI : ∀ i, IsIdealLattice ι (M i) ↑(𝔠 i * A) (y i)) (h_prod : ∏ i, 𝔠 i = 1)
    (ι' : ℂ →+* F) : ‖ι' (∏ i, (y i : ℂ) / x)‖ = 1 := by
  cases isEmpty_or_nonempty T
  · simp
  -- a product `∏ s i` is integral if each `s i ι(𝔟 i)` is and `∏ 𝔟 i = 1`
  have hle {s : T → ℂ} {𝔟 : T → (FractionalIdeal (𝓞 K)⁰ K)ˣ} (h𝔟 : ∏ i, 𝔟 i = 1)
      (hs : ∀ i, ∀ z ∈ (𝔟 i : FractionalIdeal (𝓞 K)⁰ K), ‖ι' (s i * ι z)‖ ≤ 1) :
      ‖ι' (∏ i, s i)‖ ≤ 1 := by
    have h1 : (1 : K) ∈ ∏ i, ((𝔟 i : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) := by
      have e : ∏ i, ((𝔟 i : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) = 1 :=
        (map_prod (FractionalIdeal.coeSubmoduleHom (𝓞 K)⁰ K) _ _).symm.trans (by
          rw [← Units.coe_prod, h𝔟, Units.val_one, map_one])
      rw [e]
      exact Submodule.mem_one.mpr ⟨1, map_one _⟩
    simpa using Submodule.prod_mul_map_mem_of_forall_mem (f := ι)
      (O := ι'.integralScalarSubring.toSubsemiring) Finset.univ_nonempty
      (fun i _ z hz ↦ RingHom.mem_integralScalarSubring.mpr
        (hs i z (FractionalIdeal.mem_coeToSubmodule.mp hz))) h1
  have h₁ : ‖ι' (∏ i, (y i : ℂ) / x)‖ ≤ 1 := hle h_prod fun i _ hz ↦
    hC.norm_map_le_one_of_smul_le (hM i) hd hsq ι'
      (hL.smul_le (hMI i) (Units.val_mul _ _).ge hz)
  have h₂ : ‖ι' (∏ i, (x : ℂ) / y i)‖ ≤ 1 := hle (𝔟 := fun i ↦ (𝔠 i)⁻¹)
    (by rw [Finset.prod_inv_distrib, h_prod, inv_one]) fun i _ hz ↦
      (hM i).norm_map_le_one_of_smul_le hC hd hsq ι' ((hMI i).smul_le hL
        (le_of_eq (by rw [← Units.val_mul, inv_mul_cancel_left])) hz)
  have hmul : ‖ι' (∏ i, (y i : ℂ) / x)‖ * ‖ι' (∏ i, (x : ℂ) / y i)‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ ↦ by
      rw [div_mul_div_cancel₀ x.ne_zero, div_self (y i).ne_zero], map_one, norm_one]
  exact le_antisymm h₁ (hmul ▸ mul_le_of_le_one_right (norm_nonneg _) h₂)

/-- **One scale for the conjugates of a CM lattice.** Let `d ≡ 7 (mod 8)` be prime, `K` quadratic
of discriminant `-d` with `ι(𝓞 K) = ℤ + ℤ ω`, `χ` the character with `ζ_K = ζ · L(·, χ)` and
`(L, t, a₁)` a CM lattice. There is `u` with `‖ι' u‖ = 1` for every ring homomorphism `ι'` from
`ℂ` into an ultrametric normed field, and `area(Λ_{L'}) |σ u|² = π exp(γ - Re (L'/L)(1, χ)) ·
2π / √d` for every automorphism `σ` of `ℂ` fixing `ι(K)` and every CM lattice `(L', t', σ a₁)`. -/
theorem exists_covolume_mul_norm_sq_eq [NeZero d] (hp : d.Prime)
    (hD : discr K = -(d : ℤ)) (hd : d % 8 = 7)
    (hι : ∀ z : ℂ, (∃ y : 𝓞 K, ι y = z) ↔ ∃ m n : ℤ, z = m + n * cmOmega d)
    (χ : DirichletCharacter ℂ d)
    (hχ : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s)
    {L : PeriodPair} {t a₁ : ℂ} (hC : L.IsCMLattice d t a₁) :
    ∃ u : ℂ, (∀ {F : Type*} [NormedField F] [IsUltrametricDist F] (ι' : ℂ →+* F), ‖ι' u‖ = 1) ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ x : K, σ (ι x) = ι x) →
      ∀ (L' : PeriodPair) (t' : ℂ), L'.IsCMLattice d t' (σ a₁) →
        ZLattice.covolume L'.lattice * ‖σ u‖ ^ 2 = π * Real.exp (Real.eulerMascheroniConstant -
          (deriv χ.LFunction 1 / χ.LFunction 1).re) * (2 * π / √d) := by
  obtain ⟨hιr, ⟨y₀, hy₀⟩, hst⟩ := not_isReal_and_mul_mem hp hι
  have hK : finrank ℚ K = 2 := (finrank_eq_two_and_isTotallyComplex_of_image_eq ι (I := 1)
    (τ := ⟨cmOmega d, by simpa using hp.pos⟩) one_ne_zero (by
      ext z; simpa [mem_one_iff, Submodule.mem_span_pair, eq_comm, add_comm] using hι z)).1
  obtain ⟨𝔠, h_class, h_prod⟩ :=
    Multiquadratic.exists_classGroup_mk_eq_and_prod_eq_one hK (by simp [hD, hp.primeFactors])
  obtain ⟨A, x, hL⟩ := exists_isIdealLattice hιr (hst hC)
  choose M r b₁ y hM hMI using fun 𝒞 ↦
    exists_isCMLattice_isIdealLattice (d := d) hK hιr hy₀ (𝔠 𝒞 * A)
  have hn : 12 * Fintype.card (ClassGroup (𝓞 K)) ≠ 0 :=
    Nat.mul_ne_zero (by norm_num) Fintype.card_ne_zero
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq
    (∏ 𝒞, ((y 𝒞 : ℂ) / x) ^ 12 * (M 𝒞).weierstrassCurve.Δ) (Nat.pos_of_ne_zero hn)
  refine ⟨u, fun ι' ↦ ?_, fun σ hσ L' t' hC' ↦ ?_⟩
  · -- `∏ μ_𝒞` and the discriminants are units, so `u ^ (12 h)` is one
    have hsq : Squarefree d := hp.prime.squarefree
    have hμ := norm_map_prod_div_eq_one hd hsq hC hM hL hMI h_prod ι'
    have hΔ : ‖ι' (∏ 𝒞, (M 𝒞).weierstrassCurve.Δ)‖ = 1 := by
      rw [map_prod, norm_prod]
      exact Finset.prod_eq_one fun 𝒞 _ ↦ (hM 𝒞).norm_map_weierstrassCurve_Δ_eq_one hd hsq ι'
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 ?_
    rw [← norm_pow, ← map_pow, hu, Finset.prod_mul_distrib, Finset.prod_pow]
    simp only [map_mul, map_pow, norm_mul, norm_pow, hμ, hΔ, one_pow, mul_one]
  obtain ⟨A', x', hL'⟩ := exists_isIdealLattice hιr (hst hC')
  choose M' r' hM' _ _ using fun 𝒞 ↦ (hM 𝒞).exists_galConjugate hd σ
  have hs (𝒞) : σ ((y 𝒞 : ℂ) / x) ≠ 0 := (map_ne_zero σ).2 (div_ne_zero (y 𝒞).ne_zero x.ne_zero)
  have hM'I (𝒞) : IsIdealLattice ι (M' 𝒞) ↑(𝔠 𝒞 * A') (σ ((y 𝒞 : ℂ) / x) * x') := by
    obtain ⟨B', y', hB'⟩ := exists_isIdealLattice hιr (hst (hM' 𝒞))
    exact isIdealLattice_conj hd σ hσ hC (hM 𝒞) hC'.isNormalizedPointed
      (hM' 𝒞).isNormalizedPointed hL (hMI 𝒞) hL' hB'
  have hvp : ‖σ u‖ ^ (12 * Fintype.card (ClassGroup (𝓞 K))) =
      ∏ 𝒞, ‖σ ((y 𝒞 : ℂ) / x)‖ ^ 12 * ‖(M' 𝒞).weierstrassCurve.Δ‖ := by
    rw [← norm_pow, ← map_pow, hu, map_prod, norm_prod]
    refine Finset.prod_congr rfl fun 𝒞 _ ↦ ?_
    rw [(hM' 𝒞).isNormalizedPointed.weierstrassCurve_Δ,
      (hM 𝒞).isNormalizedPointed.weierstrassCurve_Δ]
    simp [map_ofNat]
  exact covolume_mul_norm_sq_of_idealLattices hD χ hχ hK hιr h_class h_prod hL' hs hM'I hvp

end TauCeti.NumberField
